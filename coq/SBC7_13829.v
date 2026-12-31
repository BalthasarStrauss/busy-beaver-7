(* SBC7_13829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_13829_00 : ~halts (TM_from_str "1RB0LE_0LC1LB_1LF1LD_1RC1RE_0LC0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RB_1RF1RD_1LC1LE_0RC0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_01 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RE_0LF0LG_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LE_0RF0RG_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_02 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RE_0LF1LG_1RA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LE_0RF1RG_1LA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_03 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RE_0LF1LG_1RA1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LE_0RF1RG_1LA1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_04 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RE_0LF1LG_1RG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LE_0RF1RG_1LG1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_05 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RG_0LF---_1RA1LC_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LG_0RF---_1LA1RC_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_06 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RG_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LG_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_07 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE0RG_0LF---_1RA1LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE0LG_0RF---_1LA1RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_08 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE1RG_0LF---_1RA1LC_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE1LG_0RF---_1LA1RC_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_09 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE1RG_0LF---_1RA1LC_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE1LG_0RF---_1LA1RC_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_10 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LA0RD_1LE1RG_0LF---_1RA1LC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0RA0LD_1RE1LG_0RF---_1LA1RC_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_11 : ~halts (TM_from_str "1RB0LE_0LC1LC_0RG1LD_0RA---_0LF0RE_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0LG1RD_0LA---_0RF0LE_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_12 : ~halts (TM_from_str "1RB0LE_0LC1LC_0RG1RD_0LA---_0LF0RE_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0LG1LD_0RA---_0RF0LE_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_13 : ~halts (TM_from_str "1RB0LE_0LC1LC_1RE0RD_0LC0RE_0RF1RG_1LG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13829_14 : ~halts (TM_from_str "1RB0LE_0LC1LD_0LA0RD_1LE0RE_0LF1LG_1RA1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0RA0LD_1RE0LE_0RF1RG_1LA1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
