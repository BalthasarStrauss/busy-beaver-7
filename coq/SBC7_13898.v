(* SBC7_13898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13898_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0LF1RD_0RB0RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13898_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0RF1RD_1LD1LB_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13898_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0RF1RD_1LD1RA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13898_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0LF_1RC1LD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13898_04 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13898_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RC_1LE0RB_1LB1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LC_1RE0LB_1RB1RF_0RE0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13898_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RD_0LE0RG_0LA1LF_1RD0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LD_0RE0LG_0RA1RF_1LD0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [0;0;1] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RA_1RF0LB_0RD---_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_08 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RA_1RF0LB_0RD---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RA_1RF0LB_0RD---_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_10 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RA_1RF0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_11 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RF_1RF0LB_0RD0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_12 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RF_1RF0LB_0RD0LF_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13898_13 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0RF_1RF0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13898_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LE1RA_1RB0RF_0LC---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
