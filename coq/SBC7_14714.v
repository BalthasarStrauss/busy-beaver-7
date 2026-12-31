(* SBC7_14714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_00 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA0RF_0LA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA0LF_0RA1LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_01 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA0RG_0LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA0LG_0RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_02 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA1LG_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA1RG_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_03 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LF0RE_1RA1RG_0LA0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RF0LE_1LA1LG_0RA0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_04 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LG0RE_1RA0RF_0LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RG0LE_1LA0LF_0RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_05 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LF_1LG0RE_1RA0RG_0LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RF_1RG0LE_1LA0LG_0RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_06 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LG_1LG0LE_1RA1RF_0RE---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RG_1RG0RE_1LA1LF_0LE---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14714_07 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LG_1LG1RE_0LE0RF_1RA---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LD0RG_1RG1LE_0RE0LF_1LA---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14714_08 : ~halts (TM_from_str "1RB0RD_0LB1RC_0LA---_1RE0LG_1LF0RG_1LD0LF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1LC_0RA---_1LE0RG_1RF0LG_1RD0RF_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14714_09 : ~halts (TM_from_str "1RB0RD_0LB1RC_1LD1RA_0LF0RE_---0RC_1LG0LC_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_14714_10 : ~halts (TM_from_str "1RB0RD_0LC---_0LA1LD_0RE0LG_1RG0RF_1RA0LB_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14714_11 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG0LE_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG0RE_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14714_12 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG1RE_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1LE_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14714_13 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0RB_0RE1LF_1LF1RG_0LG0RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14714_14 : ~halts (TM_from_str "1RB0RD_0LC---_0LE0LD_0RE0RC_1LF1RG_0LG0RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
