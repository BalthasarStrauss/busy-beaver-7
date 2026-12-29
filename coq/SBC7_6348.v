(* SBC7_6348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6348_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD1LC_0RF1RE_1RD0RD_1RG0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_6348_01 : ~halts (TM_from_str "1RB0RF_1LC1LB_---1LD_1LE1LB_1RA1LG_1RE1RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_---1RD_1RE1RB_1LA1RG_1LE1LA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_6348_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0RB_1LE1LG_1RA0RF_1LD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD0LB_1RE1RG_1LA0LF_1RD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_6348_03 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0RB_1LE1LG_1RE0RF_1LD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD0LB_1RE1RG_1LE0LF_1RD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_6348_04 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1LC_1LE1LG_1RA0RF_0RC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD1RC_1RE1RG_1LA0LF_0LC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_6348_05 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1LC_1LE1LG_1RA0RF_1LD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD1RC_1RE1RG_1LA0LF_1RD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_6348_06 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1LC_1LE1LG_1RE0RF_0RC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD1RC_1RE1RG_1LE0LF_0LC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_6348_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1LC_1LE1LG_1RE0RF_1LD1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD1RC_1RE1RG_1LE0LF_1RD1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6348_08 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_0LE0LG_1LA1LB_0RE1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_0RE0RG_1RA1RB_0LE1LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6348_09 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_0LE0LG_1LA1LB_0RE1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_0RE0RG_1RA1RB_0LE1LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6348_10 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_0LE0LG_1LA1LB_0RE1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_0RE0RG_1RA1RB_0LE1LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6348_11 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_0LE1LG_1LA1LB_0RE1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_0RE1RG_1RA1RB_0LE1LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6348_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0LE0RE_1RA0RG_0RD1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6348_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0LE0RE_1RA1RB_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6348_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0LE0RE_1RA1RG_0RD1RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
