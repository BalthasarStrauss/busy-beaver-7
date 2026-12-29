(* SBC7_1649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1649_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE---_1LC0RA_1RE0LG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=111010 d1a=111 *)
Lemma sbc7_1649_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE0LA_1LB0RG_---0RC_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0RD_1RE0RA_1RB0LG_---0LC_0LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1649_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE0RC_0LC1LB_0RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0RD_1RE0LC_0RC1RB_0LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1649_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE0RC_0LC1LB_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0RD_1RE0LC_0RC1RB_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1649_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE0RG_0LC1LB_0RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0RD_1RE0LG_0RC1RB_0LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1649_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE0RG_0LC1LB_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0RD_1RE0LG_0RC1RB_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1649_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE1LF_0LC1LB_0RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0RD_1RE1RF_0RC1RB_0LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1649_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1RE0RB_1LF---_0LB0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1649_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1RE0RB_1LF---_0LD0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1649_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_0LE---_0RF0RD_0RA0LG_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1649_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_0LE---_0RF0RF_0RA0LG_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_1649_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE0RG_0LC1LB_0RB0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE0LG_0RC1RB_0LB0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_1649_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE0RG_0LC1LB_0RD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE0LG_0RC1RB_0LD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1011 d1a=1 *)
Lemma sbc7_1649_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE1LF_0LC1LB_0RB0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE1RF_0RC1RB_0LB0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1011 d1a=1 *)
Lemma sbc7_1649_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE1RE_0LC1LB_0RB0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE1LE_0RC1RB_0LB0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
