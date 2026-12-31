(* SBC7_20401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20401_00 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RF1LD_1LE0LC_1RF1LF_0LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0LF1RD_1RE0RC_1LF1RF_0RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20401_01 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LE1LD_0LC---_1LF0LA_0RA0RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_1RE1RD_0RC---_1RF0RA_0LA0LB_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20401_02 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LE1LD_1LE0LC_1RF1LF_0LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_1RE1RD_1RE0RC_1LF1RF_0RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20401_03 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RA0LD_1LE0LF_0RF---_0RC1LC_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20401_04 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RF0LD_1LE1RG_1LC1LB_---1LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LF0RD_1RE1LG_1RC1RB_---1RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20401_05 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RF1RD_0LF0LE_0LB1LE_0RA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;0;0] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20401_06 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LE0LD_1LE---_1LF1LB_1RF0RA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0RE0RD_1RE---_1RF1RB_1LF0LA_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20401_07 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RF1LD_1LE0LC_1RF1LF_0LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0LF1RD_1RE0RC_1LF1RF_0RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20401_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0LD_0RB---_1RF1LF_0LC0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0RD_0LB---_1LF1RF_0RC0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20401_09 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0RD_---1RC_0LA1RF_0LA1RE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0LD_---1LC_0RA1LF_0RA1LE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20401_10 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0RD_---1RC_0LA1RF_0LA1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0LD_---1LC_0RA1LF_0RA1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20401_11 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0RD_---1RC_0LA1RF_0LF1RE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0LD_---1LC_0RA1LF_0RF1LE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20401_12 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0RD_---1RC_0LA1RF_0RB1RE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0LD_---1LC_0RA1LF_0LB1LE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20401_13 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0RD_---1RC_0LA1RF_1LB1RE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0LD_---1LC_0RA1LF_1RB1LE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20401_14 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE1LD_1LE0LC_1RF1LF_0LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE1RD_1RE0RC_1LF1RF_0RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
