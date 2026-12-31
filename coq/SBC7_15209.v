(* SBC7_15209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15209_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD1RC_0RB1LE_0LF0RA_1RD0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15209_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_1LE---_1RB0LG_0LA1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_1RE---_1LB0RG_0RA1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15209_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_1LE---_1RB0LG_0LA1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_1RE---_1LB0RG_0RA1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15209_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_1LE---_1RB0LG_0LA1LE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_1RE---_1LB0RG_0RA1RE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15209_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE1RD_1LA0RE_0RB0LD_0LA---_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15209_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RF0LD_0LE---_1RF1LC_0RA0LF_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15209_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RF0LD_1RE1LD_0LD1RA_1LB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_15209_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0RF_1RA0LB_0RE1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15209_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1LE0LF_1RB1LD_0LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1RE0RF_1LB1RD_0RA0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15209_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_1RA1LE_---0LF_1LA1LG_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_1LA1RE_---0RF_1RA1RG_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15209_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE1LF_1RC1LC_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15209_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE1RD_0RC1LC_0RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15209_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE1RD_1RC1LF_0RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15209_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE1RD_1RC1LF_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15209_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RB1RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
