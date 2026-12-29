(* SBC7_3679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3679_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RA_0LE1RG_1LB0LE_0RC1LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3679_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RD_1LE1RA_0LA1LD_---0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3679_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RD_1LE1RA_0LA1LD_0RC1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3679_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RE_0LE---_1LF0LC_1RG1LA_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3679_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RE_0LE---_1LF0LE_1RG1LA_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_3679_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RF_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3679_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RB1RA_1LA0LF_1RG1RE_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3679_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RB1RA_1LA1LE_1RG1RE_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3679_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RB1RA_1LA1LE_1RG1RE_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3679_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RB1RA_1LA1LE_1RG1RE_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_3679_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1RG1LA_0LB1LC_1LE0RD_1LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1LG1RA_0RB1RC_1RE0LD_1RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3679_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LA_0RB0LD_1LA1RG_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3679_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_0LA0RE_1RC1LD_1RG---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3679_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_0RG0LA_1RC0LB_1RD---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3679_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_0RG0LA_1RC0LE_1RD---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
