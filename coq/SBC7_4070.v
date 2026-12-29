(* SBC7_4070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4070_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_1RB1LC_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_1LB1RC_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4070_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_1RB1LC_0LC1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_1LB1RC_0RC1RE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4070_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_1RB1LC_0LC1LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_1LB1RC_0RC1RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4070_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_1RB1LC_0LC1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_1LB1RC_0RC1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4070_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_1RB1LC_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_1LB1RC_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4070_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RC1LD_1LE---_1RB0LB_0LG1RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LC1RD_1RE---_1LB0RB_0RG1LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4070_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RD1RC_1LE---_1LE1LA_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LD1LC_1RE---_1RE1RA_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4070_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RE1LD_0LC0RA_1LA0RG_1LD1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4070_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RG0LD_1RE1LG_0RB---_0LD1LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LG0RD_1LE1RG_0LB---_0RD1RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4070_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RG0LD_1RE1LG_0RB---_0LD1RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LG0RD_1LE1RG_0LB---_0RD1LE_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4070_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RD1LE_0LC---_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LD1RE_0RC---_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4070_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RE---_0LC---_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LE---_0RC---_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4070_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RE---_0LC0RA_1LC1RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LE---_0RC0LA_1RC1LG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4070_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RE---_0LC1RG_1LC1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LE---_0RC1LG_1RC1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4070_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RE---_1LD0LC_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LE---_1RD0RC_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
