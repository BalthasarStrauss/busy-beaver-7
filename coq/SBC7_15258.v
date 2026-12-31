(* SBC7_15258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15258_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RF_1LA1RE_0RC0LA_0RG1RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15258_01 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1LG_1LE---_1RA1RF_0RG0LA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_15258_02 : ~halts (TM_from_str "1RB1LA_0RC1RA_1LD0RG_0LE---_0RG0LF_1LE0RA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LF0LD_1RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RF0RD_1LG1RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LC_0LF---_0LG1LA_1LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG0LD_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LF_0LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_1LC1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_1RE0RB_1LC0RF_1RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15258_11 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15258_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_1RG0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15258_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_1RG0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15258_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
