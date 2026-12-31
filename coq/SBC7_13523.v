(* SBC7_13523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_00 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LF1RD_0RB0LE_---0RB_1RD1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RF1LD_0LB0RE_---0LB_1LD1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_01 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LG1LD_0RE---_0RB1RF_0LB0LA_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RG1RD_0LE---_0LB1LF_0RB0RA_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13523_02 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LG1RD_0RB0LE_0RB1LF_0RA---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RG1LD_0LB0RE_0LB1RF_0LA---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13523_03 : ~halts (TM_from_str "1RB0LC_1LC0RC_0RE0LD_0LB0LD_1RG1RF_1LA---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13523_04 : ~halts (TM_from_str "1RB0LC_1LC0RC_0RG0LD_1LE1RA_0LF1LB_1RG---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LD0LD_1RE1LF_0RF0LB_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RD0RD_1LE1RF_0LF0RB_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_13523_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE0LD_0LE0RD_1LF---_1RG1LG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE0RD_0RE0LD_1RF---_1LG1RG_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G F [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1LD_1LC1LE_0RF1LG_1LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1RD_1RC1RE_0LF1RG_1RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RD_1LE0RB_0RG1LF_0LA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LD_1RE0LB_0LG1RF_0RA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13523_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LF1LD_0RB1LE_1RB1LG_1RB---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RF1RD_0LB1RE_1LB1RG_1LB---_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LF1RB_0LE0RC_0RB1LG_1RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RF1LB_0RE0LC_0LB1RG_1LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13523_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RA0LD_0RE0LF_1LF0RG_1RC1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RA0LD_1LE0LF_1LB0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0LA0RD_1RE0RF_1RB0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13523_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RF1LD_0LE0RF_1RF0LG_1LA0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0LF1RD_0RE0LF_1LF0RG_1RA0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13523_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RG0LD_1LE0RC_0LF---_1RG0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
