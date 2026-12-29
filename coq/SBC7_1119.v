(* SBC7_1119.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1119) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1119_00 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD0RF_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD0LF_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1119_01 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1119_02 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD1RD_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD1LD_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1119_03 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1119_04 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RD_1LE1RB_0RA0RB_1LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD0LD_1RE1LB_0LA0LB_1RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111001 d1a=111 *)
Lemma sbc7_1119_05 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1LG_0LE---_1RA0LC_0RE1RE_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1119_06 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RG_1LE0RB_0RA0RB_1LD---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1119_07 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RF_0LE0RB_1RB1LD_0RD1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_1119_08 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_0LE---_0RG0LF_1RA1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_1119_09 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LD_1LE0LB_1LG1LF_1LB0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_1119_10 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LE_1LC0LB_1LF---_1LD1LG_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_1119_11 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LF_1RE0LB_1LC0LD_1LE1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1119_12 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0RE_1LE0LG_0LB0LF_1LD---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LA_1LD0LE_1RE0RG_0RB0RF_1RD---_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_1119_13 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RF_0LE---_0RG0LF_1RA1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1119_14 : ~halts (TM_from_str "1RB0LA_0RC0RC_0RD1RG_1RE0LE_0LF0RA_1LD1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
