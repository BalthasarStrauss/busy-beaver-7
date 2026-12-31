(* SBC7_13025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13025_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1RD_0RG1RC_1RF0LD_1LE0RA_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13025_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0RD_0RE0LE_1LB1RG_1RD0LF_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13025_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_1RB0RA_1LC1RG_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13025_03 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RC_1LE0LA_0LF0RG_1LB1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LC_1RE0RA_0RF0LG_1RB1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13025_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RC_1LE0LA_0LF1RG_0RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LC_1RE0RA_0RF1LG_0LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13025_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0RB_0LE1RG_1RF1LB_0RC0LA_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RD0LB_0RE1LG_1LF1RB_0LC0RA_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13025_06 : ~halts (TM_from_str "1RB---_1LC0RD_1RC0LD_0RE1LC_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13025_07 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0RD_0RE1LE_0LF0RA_0RG1RF_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13025_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LF_1LC1RA_0LG1RE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13025_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LA0RC_1LF0RD_0LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RA0LC_1RF0LD_0RG0RF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13025_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RE1LE_0RG0LC_1RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13025_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RF1LE_0RG0LC_1RG0LC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13025_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LC_1LB0LF_0RG0LB_1RF1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13025_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RF_0RG0LB_1RB1LF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13025_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LB_0LG0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
