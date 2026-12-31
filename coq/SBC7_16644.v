(* SBC7_16644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16644_00 : ~halts (TM_from_str "1RB1RB_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16644_01 : ~halts (TM_from_str "1RB1RB_1LC1RB_0LE1RD_1LE0RB_---1LF_1RE0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_0RE1LD_1RE0LB_---1RF_1LE0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16644_02 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16644_03 : ~halts (TM_from_str "1RB1RB_1LC1RD_---0LD_0RE1LE_0LF0RG_1RA0LA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16644_04 : ~halts (TM_from_str "1RB1RB_1LC1RD_---0LD_0RE1LE_0LF0RG_1RG0LA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16644_05 : ~halts (TM_from_str "1RB1RB_1LC1RD_0LF0LD_0LE---_1LC0RG_1RF0RE_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16644_06 : ~halts (TM_from_str "1RB1RB_1LC1RD_0LG1RD_0RB1LE_1RG0LF_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LD_0RG1LD_0LB1RE_1LG0RF_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16644_07 : ~halts (TM_from_str "1RB1RB_1LC1RD_1RF0LD_0RE0LF_0LC0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16644_08 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LD0LC_1LA1LF_0RA1RC_---0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RD0RC_1RA1RF_0LA1LC_---0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16644_09 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LE0RD_0RF0LB_1RF1RG_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16644_10 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RD1RC_1LE1RB_0LF---_1RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16644_11 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD1RC_0LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD1LC_0RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16644_12 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LF1LD_1LA0LF_0RC0RB_0LG0LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1RF1RD_1RA0RF_0LC0LB_0RG0RA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16644_13 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LF1LD_1LA0LF_0RC0RB_1LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1RF1RD_1RA0RF_0LC0LB_1RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16644_14 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
