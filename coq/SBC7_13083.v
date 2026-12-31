(* SBC7_13083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LD_0LF0RA_1RG1LD_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1RG_1RF0LG_0LD0RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LB_1RF1RG_0LE0RA_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LD_1RF1LG_0LD0RA_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RB_1RF1RG_0LD0RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13083_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE---_1RF0LF_0RA1RC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13083_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE0RA_1RF0LF_1RG1RC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13083_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE1RC_1RF0LF_0RA1RG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE1RE_1RF1RB_0RA1LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13083_09 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0RD_0LE1LD_1RF1LG_0RB1LE_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RE0LD_0RE1RD_1LF1RG_0LB1RE_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13083_10 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0RD_0LE1LD_1RF1LG_0RB1LE_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RE0LD_0RE1RD_1LF1RG_0LB1RE_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13083_11 : ~halts (TM_from_str "1RB---_1LC0RC_1LG0RD_1LA0RE_0LF1LD_0RD1LC_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RG0LD_1RA0LE_0RF1RD_0LD1RC_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13083_12 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_1LC1RG_0RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0LE0RF_1RF0LF_0RA1RD_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13083_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE1RE_0LC0RA_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
