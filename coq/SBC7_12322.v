(* SBC7_12322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12322_00 : ~halts (TM_from_str "1RB1RG_0RC1RC_0LD0RA_1RE0RG_1LF0LC_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12322_01 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LB0LD_1LE0LB_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12322_02 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LB0LD_1LE1LB_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12322_03 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0RA_1LE0RF_1RC0LD_1LG0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12322_04 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12322_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD---_0LE0RF_1RF1LD_0RA0LA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12322_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD---_1LE1RA_1LF0LB_0RD0RA_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12322_07 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD0RE_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12322_08 : ~halts (TM_from_str "1RB1RG_0RC1RD_0RD0RA_1LE0RC_1LF1RE_0LA0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12322_09 : ~halts (TM_from_str "1RB1RG_0RC1RD_0RD0RA_1LE0RC_1LF1RE_0LA0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12322_10 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12322_11 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1LG_1RE---_1LF1RF_0RB0LC_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12322_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1LG_1RE---_1LF1RF_0RB1LA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12322_13 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1LG_1RE---_1LF1RF_0RB1LA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12322_14 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0LG_0LE0LD_1RG0LF_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD0RG_0RE0RD_1LG0RF_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
