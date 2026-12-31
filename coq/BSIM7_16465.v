(* BSIM7_16465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186799296 ops=21075944 p=12 *)
Lemma bsim_16465_00 : halts (TM_from_str "1RB1LC_1LA1RB_1LA0LD_0LG0LE_1RE1RF_1LD0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075960). vm_cast_no_check (eq_refl (Some true)). Qed.
