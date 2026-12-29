(* SBC7_5076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5076_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA1LE_0RE0LC_0RA1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5076_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA1LE_0RE0LC_0RA1LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5076_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA1LE_0RE0LC_0RA1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_5076_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RB0LE_0LC1LF_0RD0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5076_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RD_0RB0LE_0LF1RE_1RA1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5076_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RD_1LF0LE_1LA1LD_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LD_1RF0RE_1RA1RD_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5076_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RE_1RE0LC_0RF0RB_0RA1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5076_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5076_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5076_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5076_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5076_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5076_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE1RG_0LG0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5076_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0RE0RA_1LF0LE_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5076_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
