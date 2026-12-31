(* SBC7_18533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18533_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RG_0LA0RB_0RF1LD_0LB---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1LG_0LA0RF_1RF0LB_0RD---_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA---_1RF0LB_0RG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0LC_1RF0LB_0RD0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RA_1RF0LB_0LG---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RA_1RF0LB_1LF1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_06 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RA_1RF1LG_0RD---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_07 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RA_1RF1RG_0RD---_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_08 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RA_1RF1RG_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_09 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RD_1RF0LB_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_10 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RF_1RF1RG_0RD---_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_11 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RF_1RF1RG_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_12 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RG_1RF0LB_0LF1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18533_13 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA1RG_1RF0LB_0RD---_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18533_14 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_0LA0RB_0RC0RD_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
