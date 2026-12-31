(* SBC7_12906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12906_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RC_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12906_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE1RB_0RA1RB_0RG0LC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12906_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0RC_1RE1LG_1RF0LC_1LB1LC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0LC_1LE1RG_1LF0RC_1RB1RC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12906_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1RD_0RB0LC_0RA1LF_0LD0RG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RE1LD_0LB0RC_0LA1RF_0RD0LG_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12906_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE0LG_1RC0LC_1RG0RA_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12906_05 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE1RD_1RC0LC_1RG0RC_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12906_06 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12906_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LB0LG_1LC1RB_0RG1RA_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RB0RG_1RC1LB_0LG1LA_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12906_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_0LB0LE_0RA0LF_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_0RB0RE_0LA0RF_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12906_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LD_0LB1LG_1RB1RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RD_0RB1RG_1LB1LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12906_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LE_0LB0LG_1RB1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RE_0RB0RG_1LB1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12906_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1RC1LE_0LB0LG_1RB1LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1LC1RE_0RB0RG_1LB1RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12906_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1RC1LE_0LB0LG_1RB1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1LC1RE_0RB0RG_1LB1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12906_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1RD_1LE1LD_0LB1LG_1RB1RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1LD_1RE1RD_0RB1RG_1LB1LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12906_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1RD_1LE1LD_0LB1LG_1RB1RE_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1LD_1RE1RD_0RB1RG_1LB1LE_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
