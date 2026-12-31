(* SBC7_13051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13051_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF0LD_1LA---_0LC1RG_1LB1LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF0RD_1RA---_0RC1LG_1RB1RA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13051_01 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE1RD_1LE1LG_1LA1LD_1RB1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RE1LD_1RE1RG_1RA1RD_1LB1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13051_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_1LE0RF_0RA1LG_0LA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_1RE0LF_0LA1RG_0RA1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13051_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA1LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA1RE_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13051_04 : ~halts (TM_from_str "1RB0LB_0LC1LA_0LG1LD_0RE---_1LC0RF_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_0RG1RD_0LE---_1RC0LF_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13051_05 : ~halts (TM_from_str "1RB0LB_0LC1LA_1LE0LD_0RB---_1LF0RG_0RE1RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_1RE0RD_0LB---_1RF0LG_0LE1LA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13051_06 : ~halts (TM_from_str "1RB0LB_0LC1LD_0LC1LA_---1LE_1RF0RC_1RC1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13051_07 : ~halts (TM_from_str "1RB0LB_0LC1LD_0LF0RD_1RE0LC_1LF1RB_0RD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RD_0RF0LD_1LE0RC_1RF1LB_0LD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_13051_08 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RD1RC_1LA0RA_0LB0LF_1RB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_0LD1LC_1RA0LA_0RB0RF_1LB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13051_09 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RE1LD_0LE0RB_0RF1LG_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LE1RD_0RE0LB_0LF1RG_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13051_10 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RE1LD_0LE0RF_0RF1LG_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LE1RD_0RE0LF_0LF1RG_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13051_11 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RC_---1LC_1LG0RF_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LC_---1RC_1RG0LF_1LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13051_12 : ~halts (TM_from_str "1RB0LB_0LC1RB_1LC1LD_1LE0LA_1LF0RG_0RE---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1RC1RD_1RE0RA_1RF0LG_0LE---_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13051_13 : ~halts (TM_from_str "1RB0LB_0LC1RB_1RE1LD_1LE0RE_0RA0RF_0LC1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1LE1RD_1RE0LE_0LA0LF_0RC1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13051_14 : ~halts (TM_from_str "1RB0LB_0LC1RB_1RF1LD_1LE0RF_0RA1LG_0RA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1LF1RD_1RE0LF_0LA1RG_0LA1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
