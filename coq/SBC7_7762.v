(* SBC7_7762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_00 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD0LA_0RE0LD_0LA1RF_0RG---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_01 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_0LA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_02 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_0LA1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_03 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_04 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_05 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF1LG_0LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7762_06 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF1LG_1LC1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_7762_07 : ~halts (TM_from_str "1RB1LC_1LB0RC_0LA0LD_1RE0LG_0RF1RF_1LD1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB0LC_0RA0RD_1LE0RG_0LF1LF_1RD1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7762_08 : ~halts (TM_from_str "1RB1LC_1LB1LA_0LD0RG_1RE0LG_0RF---_1LG0RC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_0RD0LG_1LE0RG_0LF---_1RG0LC_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7762_09 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_0RE0LG_1RF1LE_0LE0RG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_0LE0RG_1LF1RE_0RE0LG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7762_10 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_0RE0LG_1RF1LE_0LF0RG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_0LE0RG_1LF1RE_0RF0LG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7762_11 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_0RE0LG_1RF1LE_1LB0RG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_0LE0RG_1LF1RE_1RB0LG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7762_12 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_0LE0RF_0LA0RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_0RE0LF_0RA0LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7762_13 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_0LE0RF_0LA0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_0RE0LF_0RA0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7762_14 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_0LG0RF_0LA0RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_0RG0LF_0RA0LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
