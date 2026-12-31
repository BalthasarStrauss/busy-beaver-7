(* SBC7_13981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD---_1RE1RG_1LA1RF_1LA0RD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13981_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RA_1LE1RD_1LF1LA_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD0LA_1RE1LD_1RF1RA_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13981_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD---_1LA0LG_1RC1LF_0LB0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD---_1RA0RG_1LC1RF_0RB0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13981_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD---_1LA0LG_1RC1LF_1LA0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD---_1RA0RG_1LC1RF_1RA0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD---_1RE1RG_1LA1RF_1LA0RD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LA1RF_0LA1RC_0RA0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_06 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LA1RF_0LA1RC_0RA0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LA1RF_0LA1RC_0RA0RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LA1RF_0LA1RC_0RA0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_09 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LA1RF_0LA1RC_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13981_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LA1RG_0RF1RC_0LD0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13981_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0LB_0LA---_1RG1LF_0RG0LC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13981_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1LA_0LA---_1RG1LF_0RG0LC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13981_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13981_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD0LA_1RE---_0LG1RF_1LC0RB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
