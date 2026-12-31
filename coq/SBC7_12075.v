(* SBC7_12075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12075_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LF1LD_0LE1LG_0RF1LB_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0RF1RD_0RE1RG_0LF1RB_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12075_01 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA0LC_1RC1LE_0LD1RF_0RG0RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12075_02 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA1LD_0LE0LG_1LB1LB_1LE0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA1RD_0RE0RG_1RB1RB_1RE0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12075_03 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA1LD_0LE0LG_1RD1LB_1LE0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA1RD_0RE0RG_1LD1RB_1RE0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12075_04 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA1LD_0LE1LG_1LB1LB_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA1RD_0RE1RG_1RB1RB_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12075_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA1LD_0LE1LG_1RD1LB_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA1RD_0RE1RG_1LD1RB_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12075_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA1RB_1RC1LE_0LD1LC_0RG0RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12075_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB0LC_1LE1LG_1RF0LB_1LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB0RC_1RE1RG_1LF0RB_1RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12075_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LC_1LE0LG_1RA0LB_1LC0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RC_1RE0RG_1LA0RB_1RC0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12075_09 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LC_1LE1LG_1RF0LB_1LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RC_1RE1RG_1LF0RB_1RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12075_10 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LD_1LE1LG_1RF0LB_1LF0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RD_1RE1RG_1LF0RB_1RF0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12075_11 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LD_1LE1LG_1RF0LB_1LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RD_1RE1RG_1LF0RB_1RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12075_12 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RC1LD_1LE1LG_1RF0LB_1LF0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LC1RD_1RE1RG_1LF0RB_1RF0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12075_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RC1LD_1LE1LG_1RF0LB_1LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LC1RD_1RE1RG_1LF0RB_1RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12075_14 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RD1RD_1LE0LB_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 20000%N. Qed.
