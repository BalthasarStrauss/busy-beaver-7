(* SBC7_13556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_13556_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0LA1LC_0LF0RB_1RB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0RA1RC_0RF0LB_1LB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_13556_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0LA1LC_0LF0RB_1RB1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0RA1RC_0RF0LB_1LB1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13556_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0RB0LD_---0LF_1LG1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0LB0RD_---0RF_1RG1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13556_03 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD0RG_1LE0LC_1LF---_0LA0LA_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13556_04 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD0RG_1LE1RA_0LF0RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13556_05 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD0RG_1LE1RA_0LF1LB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13556_06 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD0RG_1LE1RA_1LF---_1RC0LA_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13556_07 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD0RG_1LE1RA_1LF---_1RC0LA_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13556_08 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13556_09 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LG_0LF0LE_1RB1LF_0RA0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_13556_10 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LG_1RG0LE_0RF1LF_0RA0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13556_11 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_---0LE_1RB1LF_1LG0LC_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=1 *)
Lemma sbc7_13556_12 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_1LF1LE_0LG0RA_1RF1RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13556_13 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RE_1RB0LE_1RB1LF_0RF1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13556_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RE_1RB0LE_1RB1RF_0LG---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
