(* SBC7_13197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_1LE0RA_0RF0RA_1RE0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_13197_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1LE1RF_0LF0RG_1LB1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_1RE1LF_0RF0LG_1RB1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LG_1RF1RC_0LD0RA_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE---_1RF0LF_0RA1RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13197_04 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LA_1RE1LF_0LB0RB_0LD0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RD1RA_1LE1RF_0RB0LB_0RD0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13197_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13197_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1LE0RA_1LF0LD_1RF1RB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LB_0LC0RA_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_08 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LA_0LF1LE_0RB0LC_1RE1LG_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RF1RA_0RF1RE_0LB0RC_1LE1RG_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_0LF0RE_1LA0RC_0RB0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RG1RA_0RF0LE_1RA0LC_0LB0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13197_10 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_0RE0LD_1LC0RA_1RE0LG_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_13197_11 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_0RE1LE_0LF0LB_1RA1RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13197_12 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_1RB1RG_1LD1RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_13197_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LB_1RE1RF_0RB1RD_0RG0LC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13197_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_1RE1LG_1LC0RF_1LF1LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_1LE1RG_1RC0LF_1RF1RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
