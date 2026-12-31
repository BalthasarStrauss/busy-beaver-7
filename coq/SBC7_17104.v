(* SBC7_17104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_00 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LF_---1RA_0LC0LB_1RD0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_01 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0LA_0LC---_0LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_02 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0LF_0LA---_0LC0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17104_03 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0LF_0LA1RG_0LC0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17104_04 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0LF_1LB1RG_0LC0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LA---_0RF0RB_1LG0LF_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LA---_1RF0RB_0LG0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LA0RG_0RF0RB_1LD0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LA1LD_0RF0RB_1RG0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LA1LD_1RF0RB_0LD0RG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_10 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LA1LD_1RF0RB_1RG0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0LC---_0RF0RB_1LG0LF_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17104_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RE_0RE---_1RF0RB_0LG0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17104_13 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LC1LD_1LE1LA_0LF0LA_0LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LB_1RC1RD_1RE1RA_0RF0RA_0RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [0] [0] [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17104_14 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0RA_0LG0LA_0LE1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
