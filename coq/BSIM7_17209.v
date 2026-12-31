(* BSIM7_17209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1107023817143 ops=24086815 p=12 *)
Lemma bsim_17209_00 : halts (TM_from_str "1RB0LC_1LA0LE_1RD0LA_1RB0RF_1RC0RE_1RG---_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24086831). vm_cast_no_check (eq_refl (Some true)). Qed.
