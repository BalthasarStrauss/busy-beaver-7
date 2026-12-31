(* SBC7_18929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18929_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_0RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18929_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_1RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18929_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RG_1RE1LD_1RG0LF_---1RC_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18929_03 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RG_1RE1LD_1RG1LF_---0LD_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18929_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RG_1LF0LE_0LF---_0RC1LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18929_05 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD---_0RE1LF_1LF1RB_0LG0RA_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18929_06 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD0LF_1LE0RE_1LA1RC_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_0LD0RF_1RE0LE_1RA1LC_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18929_07 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD0LF_1LE0RE_1LA1RC_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_0LD0RF_1RE0LE_1RA1LC_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18929_08 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD0RB_1RE1RA_1RF1LG_0LE---_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18929_09 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1LF_0LE1RB_1RF0LE_1LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18929_10 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1LG_0LE1RB_1RF0LE_1LF0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18929_11 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LB0RE_1RC1LF_0RF0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18929_12 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1RG_1LB0RE_1RC1LF_0RF0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18929_13 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_1LF0LB_1RD1RE_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18929_14 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_1LF0LB_1RD1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
