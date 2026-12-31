(* SBC7_13007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13007_00 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_0RB1LD_1LF1LE_1RC1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_0LB1RD_1RF1RE_1LC1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13007_01 : ~halts (TM_from_str "1RB---_0LC1RC_1RF1RD_0LE0RF_1LG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13007_02 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1RD_1LB1RE_1RF0LG_0RD0RF_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13007_03 : ~halts (TM_from_str "1RB---_0LC1RD_0RD0LB_0LE0RF_1RF0LF_0RG1RA_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13007_04 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1LE0LA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13007_05 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_1RF0RG_0LC0LC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13007_06 : ~halts (TM_from_str "1RB---_0LC1RE_0LG0RD_1LE0RE_0LF1LA_1RG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_0RG0LD_1RE0LE_0RF1RA_1LG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13007_07 : ~halts (TM_from_str "1RB---_0LC1RE_0RD1RC_1LE1RF_0LF0RA_1LC0LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13007_08 : ~halts (TM_from_str "1RB---_0LC1RE_1RD1LB_0LB1RF_0RD1LC_0RG0RA_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13007_09 : ~halts (TM_from_str "1RB---_0LC1RE_1RE0LD_0RB1LF_0RF1LC_1LG0RB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE0RD_0LB1RF_0LF1RC_1RG0LB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13007_10 : ~halts (TM_from_str "1RB---_0LC1RE_1RE0LD_1RE1LF_0RF1LC_1LG0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE0RD_1LE1RF_0LF1RC_1RG0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13007_11 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1RD_1LB1RF_0RD0LE_0RG1RA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13007_12 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13007_13 : ~halts (TM_from_str "1RB---_0LC1RG_0LE0RD_1LE0RG_1RF0LD_1LA1LF_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13007_14 : ~halts (TM_from_str "1RB---_0LC1RG_1LB0LD_1RE0LA_0RF1RF_0RB0RE_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
