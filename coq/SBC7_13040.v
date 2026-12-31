(* SBC7_13040.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13040) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13040_00 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0RB_0LF0RE_1LC0RF_1LG1RC_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13040_01 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RF_0RF1LE_1LC1LD_1LA0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LF_0LF1RE_1RC1RD_1RA0RG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_13040_02 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LG_1LG0RE_0LA0RF_1RD0RA_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RG_1RG0LE_0RA0LF_1LD0LA_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13040_03 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LG_0LE1RA_1RB1RF_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13040_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RG_1RE0LF_1LD0RA_0RG1RC_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100010 d1=000010 d1a=- *)
Lemma sbc7_13040_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_0LE0RE_1RA1LF_0LC0RG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_0RE0LE_1LA1RF_0RC0LG_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [0] [0] [1;0;0;0;1;0] [0;0;0;0;1;0] [0;0;1;1;0;1] (@nil Sym) [1;0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_13040_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_1LE1RD_1RC0LF_0RG0LD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F C B [0] [1] [1;0;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13040_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RB1LE_1RD0LC_1RC0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_13040_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_0LC0RA_1LB1LC_0RG1LE_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_13040_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RD_1LE0LG_1RB0LF_1LD0RA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LD_1RE0RG_1LB0RF_1RD0LA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_13040_10 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RD_1LE0LG_1RB0LF_1LD0RA_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LD_1RE0RG_1LB0RF_1RD0LA_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13040_11 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_0LB0RA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_0RB0LA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13040_12 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_0LB0RA_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_0RB0LA_1RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13040_13 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_0RA0LG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_0LA0RG_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13040_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LA_0LB1RE_0LF1LE_1RA0LC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RA_0RB1LE_0RF1RE_1LA0RC_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
