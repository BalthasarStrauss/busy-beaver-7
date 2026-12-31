(* SBC7_8255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_8255_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB0LD_1LB0LA_0RF1RC_1RG0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LB0RD_1RB0RA_0LF1LC_1LG0RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_8255_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB0LD_1LB0LA_0RF1RC_1RG0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LB0RD_1RB0RA_0LF1LC_1LG0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_8255_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB0LD_1LB0LA_0RF1RC_1RG0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LB0RD_1RB0RA_0LF1LC_1LG0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8255_03 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB0LD_1LC1RF_1RA1RC_0LC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8255_04 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB0RD_1LA0LD_1RC1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8255_05 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB1RA_1LC0LD_1RF0LD_0LC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8255_06 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB1RA_1LC0LD_1RF1RC_0LC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8255_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB1RA_1LC0LD_1RF1RC_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8255_08 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RB1RA_1LC0LD_1RF1RC_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8255_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RC1RA_1LA0LD_1RC1RF_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8255_10 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RC1RD_1LA0LD_1RD1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8255_11 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD0LC_0LE0RF_0RG0LB_0RA0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8255_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD0LC_1LA0LF_1RA1RA_1LB0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LD0RC_1RA0RF_1LA1LA_1RB0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8255_13 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD0LC_1LA0LF_1RA1RA_1LB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LD0RC_1RA0RF_1LA1LA_1RB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8255_14 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD0LC_1LB0RF_1RA0LB_1RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
