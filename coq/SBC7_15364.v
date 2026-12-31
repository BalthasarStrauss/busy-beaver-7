(* SBC7_15364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15364_00 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RC0RD_1LE0RB_0LA1RB_0LG---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LC0LD_1RE0LB_0RA1LB_0RG---_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15364_01 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RC0RD_1LE0RB_0LA1RB_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LC0LD_1RE0LB_0RA1LB_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15364_02 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RE1LD_1RE0LB_1LA0RC_0LG0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LE1RD_1LE0RB_1RA0LC_0RG0LD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15364_03 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RE1LD_1RE0LB_1LA0RC_0LG0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LE1RD_1LE0RB_1RA0LC_0RG0LD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15364_04 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RE1LD_1RE0LB_1LA0RC_1LG0RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LE1RD_1LE0RB_1RA0LC_1RG0LD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15364_05 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LA1LD_1RE1LF_1LA0RD_0RC0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RA1RD_1LE1RF_1RA0LD_0LC0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15364_06 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE1LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15364_07 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LD1RD_0RE0LC_1LF0RB_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RD1LD_0LE0RC_1RF0LB_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15364_08 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LF1RD_---0RE_0RB1RB_0LA0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RF1LD_---0LE_0LB1LB_0RA0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15364_09 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LF1RD_---0RE_0RB1RB_0LA0LC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RF1LD_---0LE_0LB1LB_0RA0RC_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15364_10 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LF1RD_---0RE_0RB1RB_0LA0LC_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RF1LD_---0LE_0LB1LB_0RA0RC_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15364_11 : ~halts (TM_from_str "1RB1LB_1LC1LG_0RF0LD_0LE0RE_1RC1LA_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0LF0RD_0RE0LE_1LC1RA_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_15364_12 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LF1RD_0LA0RE_0RC0RB_0LD0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1RF1LD_0RA0LE_0LC0LB_0RD0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15364_13 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RF1LD_0RE0LB_---1LC_1LA0RC_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LF1RD_0LE0RB_---1RC_1RA0LC_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15364_14 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RF1LD_1RE0LB_---0RC_1LA0RC_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LF1RD_1LE0RB_---0LC_1RA0LC_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
