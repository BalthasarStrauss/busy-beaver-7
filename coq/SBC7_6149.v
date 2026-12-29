(* SBC7_6149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6149_00 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LG0RD_1RE0LB_0RF0LG_1RC---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LC_1RG0LD_1LE0RB_0LF0RG_1LC---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6149_01 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RA1RD_1LE---_0LC1LF_0RB0RG_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6149_02 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RA1RD_1LE---_0LC1LF_0RB0RG_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_03 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_0LE0LG_0LC---_1RA1RG_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_04 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_0LE0LG_0LC---_1RA1RG_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_05 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_0LF0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_06 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_0LF0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_07 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_1LB0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6149_08 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_1LB0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_09 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_1LD0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_10 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_1LD0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_11 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_1RB0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_12 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LA0LE_1RB0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_13 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LE0LE_1RB0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6149_14 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LE0LE_1RB0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
