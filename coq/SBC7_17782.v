(* SBC7_17782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17782_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_1LB1LE_1LA0LF_0LG1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_1RB1RE_1RA0RF_0RG1RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17782_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD0RG_1RF0LE_1LA1LF_1RB0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD0LG_1LF0RE_1RA1RF_1LB0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17782_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD1RG_1RF0LE_1LA1LF_1RB0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD1LG_1LF0RE_1RA1RF_1LB0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17782_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_1LE1LD_1RB0LG_0RA0LF_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD---_1RE1RD_1LB0RG_0LA0RF_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17782_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_1LE0RA_1LA1LE_---1RG_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_1RE0LA_1RA1RE_---1LG_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17782_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA1LG_0LF1RE_1LF---_0RA1LC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_0RA1RG_0RF1LE_1RF---_0LA1RC_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17782_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_0LE0LE_1LA1LF_0LA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_0RE0RE_1RA1RF_0RA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17782_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LD_1LE1LE_1LA0LF_1LC---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RD_1RE1RE_1RA0RF_1RC---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17782_08 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0LG_1LF0LE_0RF0LB_1RA0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0RG_1RF0RE_0LF0RB_1LA0LE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17782_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1RE1LB_0LE1LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1LE1RB_0RE1RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17782_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_1LF0LE_0RD---_1RC0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_1RF0RE_0LD---_1LC0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17782_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RF_1LE1LD_1RC0LG_---1RA_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LF_1RE1RD_1LC0RG_---1LA_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17782_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC0RG_0LA1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC0LG_0RA1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17782_13 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LC---_0LA1LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RA0LF_1RC---_0RA1RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17782_14 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
