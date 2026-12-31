(* SBC7_16762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16762_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RG1LD_0LC0LE_0RA1LD_0LD---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16762_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RG1LD_1RE0LD_0LC0RA_0RE0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16762_02 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1LD_1RF0LE_1LD0RB_0LE0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16762_03 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1LD_1RF0LE_1LD0RB_0LE0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_16762_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LF1RD_1LE---_1RE0LC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_0RF1LD_1RE---_1LE0RC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16762_05 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LG0RD_0LE0RF_1LC---_1LD0RA_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16762_06 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RG0LD_1LF1RE_0RD---_0LC0LA_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16762_07 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RG0LD_1LF1RE_0RD---_0LC0RB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16762_08 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RG0LD_1LF1RE_0RD---_0LC0RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16762_09 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RG0LD_1LF1RE_0RD---_0LC0RG_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16762_10 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA1RD_1LC0LE_1LB1LF_1RA0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16762_11 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA1RD_1LC0LE_1LB1LF_1RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16762_12 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RD0LC_1LE1RB_1LC1RF_---0RD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16762_13 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RD0LD_0RA1LE_0LC0RF_1LD0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16762_14 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0LD_1LG1LE_1LC---_1LC0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
