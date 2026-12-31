(* SBC7_8387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8387_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RA_1LE1LD_0LF0LC_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LA_1RE1RD_0RF0RC_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8387_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_1LE0LC_1LA0RA_0LB1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8387_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_1LE0LC_1LA1LE_0LB1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8387_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_1RE0LC_1LA1LE_0LB1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_8387_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1LG_1RB0LE_1LC0RA_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1RG_1LB0RE_1RC0LA_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_8387_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1LG_1RB0LE_1LC0RD_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1RG_1LB0RE_1RC0LD_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_8387_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RG_0LA0LE_0LA0LF_0RC---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8387_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RG_0LE0LD_1RF1LD_0RC---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8387_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA---_0LF0LE_0RD0RA_1LA1RE_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_8387_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0LA_1RE0LE_1LB0RF_0RA---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_8387_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RG_0LE0RA_1LF1RE_1RD0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_8387_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RG_1RE0LE_0LF0RA_1LD1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8387_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0LE0LE_1LA1RF_0RD0RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_8387_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_1RG1LE_1LF0LE_1RB0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD---_1LG1RE_1RF0RE_1LB0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8387_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0RA_0RE1RE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
