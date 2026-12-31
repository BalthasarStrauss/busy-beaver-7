(* SBC7_12077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12077_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RA1RD_0RE0LB_1RA0RF_1RG---_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12077_01 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RB0LD_1LE1RF_1LC0LG_0LF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LB0RD_1RE1LF_1RC0RG_0RF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_02 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RB1LD_0LE1LG_0RF1LB_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LB1RD_0RE1RG_0LF1RB_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_03 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RC1LD_0LE1LG_0RF1LB_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LC1RD_0RE1RG_0LF1RB_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12077_04 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD1LC_0LF1LE_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12077_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD1LC_0RA1LE_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD1LD_0LE0RA_1LC1LG_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LD1RD_0RE0LA_1RC1RG_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12077_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE1LD_0LC1LD_0RA0RE_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12077_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE0RA_1LC0LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE0LA_1RC0RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_09 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE0RA_1LC1LG_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE0LA_1RC1RG_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_10 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE1LG_1LC1LB_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE1RG_1RC1RB_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_11 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE1LG_1LC1LE_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE1RG_1RC1RE_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12077_12 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RF1LD_0LE1LG_1LC1LE_1RE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LF1RD_0RE1RG_1RC1RE_1LE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_12077_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RG0LD_1LE---_0RA1LF_0LB0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LG0RD_1RE---_0LA1RF_0RB0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12077_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1RA1LG_0LD0RA_0RE0RG_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
