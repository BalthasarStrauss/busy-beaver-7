(* SBC7_3948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3948_00 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_1LA0RE_1RD0RA_1LG1LC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RA1LD_1RA0LE_1LD0LA_1RG1RC_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3948_01 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_1RE1LD_1RG1RF_0LG0RE_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3948_02 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_1RE1LD_1RG1RF_1LC0RE_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_3948_03 : ~halts (TM_from_str "1RB0LF_1LC---_0LD0RD_1RG1RE_1LA1RD_0LC0RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3948_04 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RD1RE_0RA0RF_0RG0RD_0LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3948_05 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RD_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3948_06 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RD_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3948_07 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RD_0LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3948_08 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RE1RG_1RF0RD_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3948_09 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RE1RG_1RF0RF_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3948_10 : ~halts (TM_from_str "1RB0LF_1LC---_0LE0RD_0RF0LB_1RF1RB_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3948_11 : ~halts (TM_from_str "1RB0LF_1LC---_0LF0RD_0RE1LE_1RA1RG_1RD1LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3948_12 : ~halts (TM_from_str "1RB0LF_1LC---_0LF0RD_0RE1LE_1RA1RG_1RD1LC_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3948_13 : ~halts (TM_from_str "1RB0LF_1LC---_0LF0RD_0RG1LE_1RA0RC_1RD1LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3948_14 : ~halts (TM_from_str "1RB0LF_1LC---_0LF0RD_0RG1LE_1RA1RF_1RG1LC_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
