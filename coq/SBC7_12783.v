(* SBC7_12783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF1RG_1RD0LE_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1RD0LF_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1RG_0LF0RA_1LD1LD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RG_1RF1RG_0LD0RA_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE0LD_1RF1RB_0RA1RB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1RF_1RF0LD_0RE0RA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RD0LE_1LF1RD_1RG0LE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RE0RA_1RD0LF_1LE0LD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12783_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LF_1RB1RA_1LG0RE_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0LE0RF_1RF0LF_0RA0LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12783_10 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0RE1LE_0LF0RG_1LC0RD_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_11 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1RE0LD_0LF0RA_1LD0RE_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_12783_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LA1LD_0RB1LE_1RB1LF_0LB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RA1RD_0LB1RE_1LB1RF_0RB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12783_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0LD_1LC0RG_1LF0RB_1RF1RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12783_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RB_0LE0RC_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE0LB_0RE0LC_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
