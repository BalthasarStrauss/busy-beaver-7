(* SBC7_19045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10111 d1=10110 d1a=1 *)
Lemma sbc7_19045_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LB_1RA0LB_1RA0RD_1LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RB_1LA0RB_1LA0LD_1RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;1;1;1] [1;0;1;1;0] [0;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19045_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_0LB0LE_0RC1LG_1RA1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_0RB0RE_0LC1RG_1LA1LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19045_02 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_0LB0LE_0RF1LG_1RA1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_0RB0RE_0LF1RG_1LA1LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19045_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LC0LF_0LC---_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19045_04 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RD1LB_0RE1LD_0LA0LF_1RC0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LD1RB_0LE1RD_0RA0RF_1LC0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_19045_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RE0LD_1LB0LG_1RF1LE_---0RA_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LE0RD_1RB0RG_1LF1RE_---0LA_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19045_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LG1RD_1RE0LE_0RC1RF_0LB---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_0LB1RF_0RC---_1LF0LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_0RB1LF_0LC---_1RF0RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19045_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LB1LB_1LD0RF_1RA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_1RB1RB_1RD0LF_1LA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_0LC1RA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_0RC1LA_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_0LF1RA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_0RF1LA_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_11 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_0LG1RA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_0RG1LA_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_1LA1RA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_1RA1LA_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_13 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_1LE1RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_1RE1LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19045_14 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_1RA1RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_1LA1LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
