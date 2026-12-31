(* SBC7_20018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20018_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE1LC_1RA1RF_1RG1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20018_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LE1LC_1RA0LG_---0LD_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_20018_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE0LD_1LE0LG_0RF0LB_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_20018_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE0LD_1LE0LG_0RF1LE_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_20018_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1LE0LG_0RF0LB_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_20018_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1LE0LG_0RF1LE_0RA0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_20018_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1LE0LG_0RF1LE_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20018_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1RE0RD_0LF---_0LC1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA0RD_1LE0LD_0RF---_0RC1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20018_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE0LG_0LB0LF_0LC1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE0RG_0RB0RF_0RC1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20018_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RD0LD_0LB1LE_1RA0LC_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20018_10 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RD0LD_1LE1LG_0RF---_0RA0LB_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=101010 d1=100010 d1a=1 *)
Lemma sbc7_20018_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RE0LD_0LB0RD_1LG1LA_0RC---_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LE0RD_0RB0LD_1RG1RA_0LC---_1RG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [1;0;1;0;1;0] [1;0;0;0;1;0] [1;1;1;1;1;1] [1] [1;0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20018_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LA1LD_0LE1LG_0LB1RB_1RD0RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RA1RD_0RE1RG_0RB1LB_1LD0LE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_20018_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE0LD_1LB0LG_0RA---_1LB0RC_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20018_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF0LD_0LE0LG_0LB---_1RA0RD_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
