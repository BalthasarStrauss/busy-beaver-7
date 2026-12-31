(* SBC7_14766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14766_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RA_0LE1LG_0LB0RA_1LE1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LA_0RE1RG_0RB0LA_1RE1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14766_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LF0LC_1LC0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RF0RC_1RC0LG_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14766_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---1LE_0LF0LC_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---1RE_0RF0RC_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_14766_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LB_1RE1RF_---0RA_1LG0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RB_1LE1LF_---0LA_1RG0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14766_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1LE---_0LF0LG_1RE0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1RE---_0RF0RG_1LE0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14766_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA0LB_1LE---_1RF0RF_0LA1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14766_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA0LD_0LE1RD_0RC0LB_1RG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14766_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA1LB_1LG1RE_0RB0LF_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14766_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RC1LD_1LE0RG_1RB1RE_1RE1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14766_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_0LE1LC_0RG1LA_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14766_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0RE1RG_0LB0RA_1RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14766_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE1LD_0LB1LG_---0RA_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE1RD_0RB1RG_---0LA_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14766_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LA1RD_0LE0RE_0LF1RA_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_14766_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LB_1RE1LA_1RF1RC_---1LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RB_1LE1RA_1LF1LC_---1RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14766_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE0LD_1LB0LG_1RF0LA_0RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RE0RD_1RB0RG_1LF0RA_0LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
