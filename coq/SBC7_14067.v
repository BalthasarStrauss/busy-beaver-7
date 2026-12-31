(* SBC7_14067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14067_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1RF_1LA1LE_0LG0LD_1RA---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0RD1LF_1RA1RE_0RG0RD_1LA---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14067_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RF_1LD1RA_1LA0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14067_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1RE1RD_1LF0LC_1LA0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14067_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LA_1LB0RG_1RC0LF_1LB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14067_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LA_1LE0RG_1RC0LF_1LB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14067_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LC_0LE1RF_1LC1LG_---1RA_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14067_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LC_0LE1RF_1LC1LG_1LE1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14067_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LF_1LE0RG_1RC0LF_1LB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_14067_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RB_1RE1RA_1RF1LG_0LE---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14067_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD1RG_0RA---_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14067_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LG0LA_1LF0RC_1RB0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14067_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LG0LA_1LF0RE_0LC0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14067_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LA0LA_1LF1RD_0LG0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14067_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LF0LA_1LD1RG_0RG---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14067_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LG0LA_1LF0RC_0LG0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
