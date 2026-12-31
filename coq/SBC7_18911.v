(* SBC7_18911.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18911) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_01 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LG_0RF0LA_0LB1RD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0RD_0LE0RB_1LG1RF_1RC0LC_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE1LF_1RF0LD_0LA0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE0RA_1RC0LC_1RG1RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_05 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE0RA_1RC0LC_1RG1RE_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_06 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE0RA_1RC0LC_1RG1RE_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_07 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE0RA_1RC0LC_1RG1RE_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_08 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE1LE_1RC0LC_1RG1RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_09 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0LD_1RE0LE_0RF0LA_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_10 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0RD_0LG0RE_0LF0RA_1RC0LC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18911_11 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0RD_0LG1RE_0LF0RA_1RC0LC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18911_12 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1LD_0RE1LB_0RB1RF_0RG0LD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18911_13 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LE_0LF0LA_0RG1RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [0] [0] [1;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18911_14 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1RG_1LC0LB_1LE0RD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1LG_1RC0RB_1RE0LD_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
