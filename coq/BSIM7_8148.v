(* BSIM7_8148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43007104614 ops=36677119 p=6 *)
Lemma bsim_8148_00 : halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1RE_1LA1LG_0LE0RA_---0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36677135). vm_cast_no_check (eq_refl (Some true)). Qed.
