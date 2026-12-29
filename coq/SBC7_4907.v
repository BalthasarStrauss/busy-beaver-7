(* SBC7_4907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4907_00 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RF_1RB0LE_1LA1LC_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4907_01 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RF_1RB0LE_1LD1LC_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4907_02 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RF_1RB0LE_1LD1LC_1RG0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4907_03 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RE_1RB0LE_1LA0LF_0LG0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4907_04 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RE_1RB0LE_1LA0LF_1LG1LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4907_05 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RG_0RA1RE_1LF0LD_1RA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4907_06 : ~halts (TM_from_str "1RB0RA_1RC1RE_0LD---_1LF0LE_0LD0RF_1RG1LE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4907_07 : ~halts (TM_from_str "1RB0RA_1RC1RE_0LD---_1LG1RE_0RF0RG_0LD0LD_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4907_08 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD---_1LE0LF_0LF0RG_1LG1RC_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4907_09 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD0LC_0LE0LC_1LF0RG_1RA1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4907_10 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD0RB_1RE---_0LF0RG_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4907_11 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD0RF_1RE---_0LF0RG_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4907_12 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD1RB_1RE---_0LF0RG_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4907_13 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD1RF_1RE---_0LF0RG_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4907_14 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD---_1RA1LE_0LF0RD_0RG1RF_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
