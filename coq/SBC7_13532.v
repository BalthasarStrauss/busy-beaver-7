(* SBC7_13532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_1LC0LB_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_1LC0LB_0RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_1LC0LE_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_1LC0LE_0RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13532_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_1RE0RA_---1LB_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_1RE0RA_---1LB_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_1RE0RA_---1LB_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_---0LD_1RE0LD_0LF0RA_1RA1LD_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13532_08 : ~halts (TM_from_str "1RB0LC_1LC0RG_---1RD_1RA1LE_1RF0LE_0LD0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_13532_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_1LE---_1RF1LF_1LB1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_1RE---_1LF1RF_1RB1LA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F E [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_13532_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LC_1LE0LB_0RF0RD_1RA1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [0] [0] [0] [0] [1;1;0] [1;0;0] [1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_11 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LD_1RE1LB_1RF---_0RB0LA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RD_1LE1RB_1LF---_0LB0RA_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13532_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13532_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13532_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0RD_---1LC_0RF1LG_1LA0RC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0LD_---1RC_0LF1RG_1RA0LC_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
