(* SBC7_2705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2705_00 : ~halts (TM_from_str "1RB0LD_1LC---_0LA0RD_1LF1RE_1LA1RF_1LG0LC_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0RA0LD_1RF1LE_1RA1LF_1RG0RC_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2705_01 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE0RC_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_02 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_03 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_04 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_05 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_06 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_07 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2705_08 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_1RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2705_09 : ~halts (TM_from_str "1RB0LD_1LC---_0LD0RA_1RE1LG_0RF0LC_1LC1RE_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0RD0LA_1LE1RG_0LF0RC_1RC1LE_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2705_10 : ~halts (TM_from_str "1RB0LD_1LC---_0LD0RD_1RE1LC_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2705_11 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RA_0LE0RB_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0RD1LA_0RE0LB_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2705_12 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RA_1RE1LC_0RF0LG_1RC1RD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2705_13 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RA_1RE1LC_0RF1LG_1RA1RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2705_14 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RA_1RE1LC_0RF1LG_1RA1RD_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
