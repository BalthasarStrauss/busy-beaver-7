(* BSIM7_7075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211108438748554 ops=38273309 p=12 *)
Lemma bsim_7075_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA1RD_0RE0LA_0RG0LC_1RB---_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38273325). vm_cast_no_check (eq_refl (Some true)). Qed.
