(* SBC7_14465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14465_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_---0LD_1LE1LE_1LA0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1LF_---0RD_1RE1RE_1RA0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14465_01 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE0RD_0RB1RC_1RD0LE_0RC1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14465_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1LD_0LE1LG_1LB---_0RA0RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14465_03 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1LD_0LE1RF_1LB---_0RA0RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14465_04 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA0RD_1LE0LB_0LF---_0LB1LC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14465_05 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RE0LD_1LB1LA_1RF---_0RD0RB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14465_06 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RE0LD_1LB1LA_1RF---_0RD1RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14465_07 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RE_0LE0RA_1RG0LF_1LD0LF_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14465_08 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RE_0LE1LG_1RG0LF_1LD0LE_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14465_09 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RE_0LE1LG_1RG0LF_1LD0LF_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14465_10 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RE_0LE1LG_1RG0LF_1LD1RD_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14465_11 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RE_1RE0LD_1RG0LF_1RA1RC_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14465_12 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RE_0LE1RA_1RG0LF_0RC1LD_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14465_13 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RE_0LE1RA_1RG0LF_0RC1LD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_14465_14 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RE_0LE1RG_1RG0LF_1LD0RE_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
