(* SBC7_14891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14891_00 : ~halts (TM_from_str "1RB0RE_0RC1RC_1RD0LE_1LC0RG_0RF1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14891_01 : ~halts (TM_from_str "1RB0RE_0RC1RC_1RD0LE_1LC0RG_0RF1RB_0LD1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14891_02 : ~halts (TM_from_str "1RB0RE_0RC1RD_0LD---_1LA1RG_0RD0LF_1LD---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14891_03 : ~halts (TM_from_str "1RB0RE_0RC1RD_0LD0LC_1LE0RF_1RG0LA_1LC0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_0RD0RC_1RE0LF_1LG0RA_1RC0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14891_04 : ~halts (TM_from_str "1RB0RE_0RC1RD_0LD1RG_0LE0RG_1RF1LC_0RA---_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_0RD1LG_0RE0LG_1LF1RC_0LA---_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_05 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_0RE0RB_0RF1LC_0RG0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_06 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_07 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14891_08 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14891_09 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_10 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_11 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_1RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_12 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_1RG0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_13 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_0RF1LC_1RG0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14891_14 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1LG1LC_0LC0LD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
