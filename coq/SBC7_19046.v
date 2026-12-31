(* SBC7_19046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19046_00 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_0LB0LC_0RF---_1RA1RA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_0RB0RC_0LF---_1LA1LA_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19046_01 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA1LD_1LB0LC_0RC0RF_---1RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA1RD_1RB0RC_0LC0LF_---1LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19046_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RF1LD_1LE0RA_0LC0LF_0RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1LF1RD_1RE0LA_0RC0RF_0LD---_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19046_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19046_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RG0LD_1LE1LF_1RB1RB_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LG0RD_1RE1RF_1LB1LB_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19046_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB0LD_1LC1RD_1RG1RF_0RA0LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19046_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RG0LD_1RA1LE_0LG0LF_1LD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LG0RD_1LA1RE_0RG0RF_1RD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19046_07 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LB_0LB1RE_1RF1RG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19046_08 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LB_1LC1RE_1RF1RG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19046_09 : ~halts (TM_from_str "1RB0RE_1LC1RC_0RA1LD_1RE1RF_1RB0LF_---0LG_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19046_10 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0LB_1RE1RA_0RA1RF_0LC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19046_11 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0LB_1RE1RA_0RA1RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19046_12 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_1RE0LG_0RB1LF_---0RA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19046_13 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_1RE0LG_0RB1LF_---0RA_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19046_14 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_1RE1LG_0RB1LF_---0RA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
