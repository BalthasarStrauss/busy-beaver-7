(* SBC7_14713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14713_00 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA0LF_1RE---_1RB0RG_0LE0RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA0RF_1LE---_1LB0LG_0RE0LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14713_01 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA0LF_1RE---_1RB0RG_0LE0RC_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA0RF_1LE---_1LB0LG_0RE0LC_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14713_02 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA0LF_1RE---_1RB0RG_0LE0RC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA0RF_1LE---_1LB0LG_0RE0LC_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_03 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF0RE_1LA---_0LA1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14713_04 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF0RE_1LA---_0LA1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_05 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF0RE_1LA---_0LA1RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_06 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LA1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_07 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LA1RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14713_08 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LE1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_09 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LE1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_10 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LE1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14713_11 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LE1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14713_12 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA0RF_0LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA0LF_0RA0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14713_13 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA0RF_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA0LF_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14713_14 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA0RF_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA0LF_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
