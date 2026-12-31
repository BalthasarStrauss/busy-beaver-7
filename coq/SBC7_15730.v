(* SBC7_15730.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15730) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LB_1RB0LA_0RC1LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_01 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LB_1RB1RG_0RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15730_02 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LB_1RD0RG_0RD0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15730_03 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LB_1RD1RG_0RD0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15730_04 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LB_1RF0LA_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_05 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LF_1RB0LA_0RC1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_06 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LF_1RB0LA_0RC1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_07 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LF_1RB0LG_0RC1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LG_1RB0LA_0RC---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15730_09 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LG_1RB0LA_0RC---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15730_10 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1RG_1RB0LA_0RC---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_15730_11 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RG_0LE0LA_0LA0LF_1RC---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15730_12 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0LC_0LE0RA_1LA0LE_1RG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0RC_0RE0LA_1RA0RE_1LG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15730_13 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0LD_0LE1RG_1LA1LE_0RF1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0RD_0RE1LG_1RA1RE_0LF1LB_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15730_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD1LC_0LE0RA_1LA0LE_1RG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD1RC_0RE0LA_1RA0RE_1LG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
