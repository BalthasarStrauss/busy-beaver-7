(* SBC7_13757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13757_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RD_0RE1LE_0LF0RB_1RB1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13757_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RE_1LF1LB_0LE0RB_0LA1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LE_1RF1RB_0RE0LB_0RA1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13757_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RF_1LB1LE_0RC---_0LF0RB_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LF_1RB1RE_0LC---_0RF0LB_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13757_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RB_1RB0LE_1RA1LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LB_1LB0RE_1LA1RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13757_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RB_1RB0LE_1RD1LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LB_1LB0RE_1LD1RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13757_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD0LF_1LE1LB_0LA1LE_0RA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD0RF_1RE1RB_0RA1RE_0LA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_13757_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1LF_1LE0LC_0LB0LD_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD1RF_1RE0RC_0RB0RD_1RE1LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13757_07 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1LF_1LE0RC_0LB1LA_0LE0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD1RF_1RE0LC_0RB1RA_0RE0RC_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13757_08 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RF_1LE1LB_0LA1LE_1LB0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD1LF_1RE1RB_0RA1RE_1RB0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13757_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA---_0RF1LE_1LA0RD_1RG0LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13757_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA---_0RF1LE_1LA0RD_1RG1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13757_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG1LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13757_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1LA1LE_0RB0LA_1LD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_1RA1RE_0LB0RA_1RD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13757_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1LA1LE_1RB0LA_1LD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_1RA1RE_1LB0RA_1RD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13757_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1LA1LE_1RB0LA_1LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_1RA1RE_1LB0RA_1RD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
