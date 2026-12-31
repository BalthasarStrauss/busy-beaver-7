(* SBC7_14542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14542_00 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RF1LD_0LE0RE_1LB1RF_0LG---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14542_01 : ~halts (TM_from_str "1RB0RB_0LC1RD_1LF1LD_0LE0RE_1LB1RG_0RF0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14542_02 : ~halts (TM_from_str "1RB0RB_0LC1RD_1LF1LD_0LE0RE_1LB1RG_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14542_03 : ~halts (TM_from_str "1RB0RB_0LC1RD_1LG0RD_1RE---_1LF0RA_1RB0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_04 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_05 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_06 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_07 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_08 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_09 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14542_10 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_1RF0RA_0RG0LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_11 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RD1RE_1RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14542_12 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1RC_0RG1LE_0LF0RF_1LB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14542_13 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1RD_1LA0RG_1LF0RC_---1LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_0RD1LD_1RA0LG_1RF0LC_---1RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14542_14 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LF1RD_1RE---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
