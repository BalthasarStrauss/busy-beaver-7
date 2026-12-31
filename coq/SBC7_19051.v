(* SBC7_19051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE0LE_0RB1RG_0RA1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_19051_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LA_0RA0LA_0RG1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0LC_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19051_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0RA_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19051_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0RD_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19051_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0RG_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RG_0LE0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19051_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RG_0LE1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19051_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LD_1LE1RB_0LF1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19051_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_0RB1LG_1RD1LB_0RB0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_0LB1RG_1LD1RB_0LB0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF0RD_---0RE_0LB0RG_1RG0LA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF0RD_0LA1RD_0RB0RG_1RE0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF0RD_0RA1LD_0RB0RG_1RE0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF0RD_0RB0LE_0RB1LG_1RE0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19051_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF0RD_1RB0LE_0RB1LG_1RE0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
