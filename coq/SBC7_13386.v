(* SBC7_13386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_00 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13386_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0LD0LG_1RF1LE_1LF1RC_0RA1LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1LC_0RD0RG_1LF1RE_1RF1LC_0LA1RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_04 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RC_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RC_0RE1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_08 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_09 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LD_1LE1RF_0LF---_0RG1LG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_10 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LE_1LE1RD_0LA1RF_---0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13386_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13386_13 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RF_1LE1RA_0LA1RF_0LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13386_14 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RF_1LE1RA_0LA1RG_0LD---_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
