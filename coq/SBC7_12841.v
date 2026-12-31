(* SBC7_12841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_0LD0RG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12841_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LF_0LE1RA_1LG0RE_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12841_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0RE1LG_0LB0RA_1RB1RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12841_03 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0LE0RF_1RF0RG_0RA0LF_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_04 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1RE0LD_0LF0RA_1LD0RE_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_05 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RD_0LE0RC_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE0LD_0RE0LC_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_06 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LB_0LC0RA_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LC_0LC0RA_1RG0LG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12841_08 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LD_0LC0RA_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LF_0LC0RA_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12841_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LF_0LC0RA_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12841_11 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE1LF_0LC0RA_1RG0LG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12841_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE1RC_1RB0RA_0RG1LF_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LA_0LF1LE_0RB0LC_1RE1LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RF1RA_0RF1RE_0LB0RC_1LE1RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12841_14 : ~halts (TM_from_str "1RB---_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC0LG_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
