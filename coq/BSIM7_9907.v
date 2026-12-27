(* BSIM7_9907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=273286096847454 ops=43311801 p=12 *)
Lemma bsim_9907_00 : halts (TM_from_str "1RB1LC_0LA1LE_1RD---_0LE1LD_0LF1RG_1LA1LG_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43311817). vm_cast_no_check (eq_refl (Some true)). Qed.
