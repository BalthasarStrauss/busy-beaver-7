(* SBC7_10912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10912_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RF0RD_0LE---_1LB1RG_0RE0LE_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10912_01 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RG0LD_1RE0LD_1LF---_1RE0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10912_02 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RG0LD_1RE0LF_1LF---_1RE0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10912_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RG0LD_1RE1LB_1LF---_1RE0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10912_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_---0LD_1RE1LF_0RF0LG_1LA0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10912_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LC1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10912_06 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LC1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10912_07 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LF1RD_1LE---_1RE0LC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_0RF1LD_1RE---_1LE0RC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10912_08 : ~halts (TM_from_str "1RB1RC_0LC0RG_0RG0LD_0LE---_1RF1LB_0LA1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_0LG0RD_0RE---_1LF1RB_0RA1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10912_09 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LA1LD_0LE0LB_0RF0RD_0RA0LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10912_10 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LA1LD_0LE0LB_0RF0RD_0RA1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10912_11 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LA1LD_0LE0LB_0RF0RF_0RA1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_10912_12 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LA1LD_0LE0LB_0RF1RF_0RA0LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10912_13 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LA1LD_0LE0LB_0RF1RF_0RA1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_10912_14 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LA1LD_0LE0LB_1LF0RF_0RA1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
