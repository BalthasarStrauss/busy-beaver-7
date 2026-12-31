(* SBC7_13763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13763_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LA1LE_0RA---_1RG0LE_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13763_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LA1LE_0RA---_1RG1RB_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13763_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RE0LC_1RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13763_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RE0LC_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13763_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RE0LC_1RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13763_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RF0LC_1RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13763_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_0RF1LE_0RE0LC_0LA---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13763_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_0RF1LE_0RE0LC_0LG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13763_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1LE1RE_0LF0RG_---1LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13763_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1LE1RE_0LF0RG_---1LG_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13763_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1RE1LD_0LG0LF_---1LA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13763_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1RF1LE_0RE0LC_0LG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13763_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LD_1LA1RE_0LA0RF_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13763_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LD_1LE1RE_0LF0RG_---1LG_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_13763_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LF_1LC0RE_0RC0RF_1LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1RF_1RC0LE_0LC0LF_1RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0;1] 15000%N. Qed.
